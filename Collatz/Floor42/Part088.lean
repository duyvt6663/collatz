import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 88 of 171 (112 runs). -/

namespace Collatz.Floor42.Part088

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  12, 268, 396, 76, 332, 108, 236, 492, 156, 348, 220, 476, 2, 130, 386, 66, 322, 194, 450, 34,
  290, 162, 418, 98, 354, 226, 482, 18, 274, 146, 402, 82, 210, 466, 10, 266, 138, 394, 74, 330,
  458, 106, 234, 490, 14, 270, 142, 462, 30, 286, 414, 62, 318, 190, 126, 382]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 734, 722, 539, 0, 527, 0, 531, 534, 359, 0, 359, 536, 543, 0, 0, 368, 352, 364, 349, 0, 0,
  544, 574, 0, 369, 358, 0, 356, 364, 525, 0, 549, 375, 350, 0, 368, 362, 0, 370, 0, 363, 547, 538,
  0, 0, 744, 741, 537, 0, 575, 382, 358, 0, 0, 543, 547, 750, 0, 745, 535, 543, 0, 0, 751, 731,
  931, 0, 905, 560, 535, 0, 0, 736, 738, 529, 0, 537, 369, 351, 0, 0, 542, 542, 358, 0, 357, 752,
  743, 0, 0, 561, 529, 358, 0, 363, 0, 355, 352, 546, 0, 524, 731, 0, 725, 547, 559, 0, 0, 378,
  378, 536, 0, 573, 362, 343, 0, 0, 541, 551, 354, 370, 0, 360, 0, 356, 0, 366, 369, 530, 0, 584,
  535, 549, 0, 0, 365, 350, 357, 0, 355, 0, 355, 347, 0, 360, 349, 542, 0, 581, 0, 370, 358, 526,
  554, 0, 0, 751, 726, 517, 0, 537, 0, 540, 535, 364, 0, 361]

theorem paths_eq : openPaths subDepth (top 88) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 88) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 3 7 9 12 16 19 23 26 30 33 37 42 46 47 48 51 55 57 59 60 64 65 66 68
  69 73 74 75 78 82 84 87 88 91 93 98 101 102 104 105 109 111 114 118 120 125
  129 132 136 140 145 147 151 153 157 158 159 163 165 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 88) :=
  covered_of_runs_from hV (top_valid 88) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part088
