import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 124 of 171 (112 runs). -/

namespace Collatz.Floor42.Part124

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  388, 68, 196, 452, 340, 212, 468, 52, 308, 116, 244, 500, 338, 210, 466, 50, 306, 178, 114, 370,
  242, 498, 10, 266, 138, 394, 74, 330, 202, 458, 42, 298, 170, 426, 106, 362, 234, 314, 186, 442,
  122, 378, 250, 506, 6, 262, 134, 38, 294, 422, 102, 358, 182, 374, 246, 502]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  355, 352, 0, 0, 346, 353, 377, 363, 0, 0, 548, 555, 376, 349, 0, 0, 555, 543, 354, 0, 355, 534,
  554, 0, 0, 360, 363, 0, 557, 546, 731, 732, 0, 0, 555, 560, 0, 361, 359, 529, 0, 525, 358, 375,
  0, 0, 535, 543, 369, 0, 354, 362, 371, 0, 547, 0, 551, 363, 350, 0, 0, 725, 733, 546, 0, 570,
  532, 573, 0, 0, 761, 755, 919, 0, 913, 765, 723, 0, 0, 725, 789, 580, 0, 555, 378, 365, 0, 0,
  539, 547, 568, 0, 542, 722, 745, 0, 0, 560, 539, 384, 0, 356, 558, 544, 0, 0, 357, 381, 378, 0,
  358, 0, 360, 365, 547, 0, 537, 384, 370, 0, 0, 539, 526, 720, 0, 726, 542, 532, 0, 0, 383, 357,
  542, 0, 586, 360, 358, 0, 0, 372, 361, 0, 743, 739, 531, 0, 555, 0, 549, 582, 364, 0, 401, 553,
  566, 0, 0, 357, 347, 0, 380, 352, 545, 0, 554, 369, 355, 0]

theorem paths_eq : openPaths subDepth (top 124) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 124) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 10 12 16 18 21 25 28 30 31 34 37 39 42 46 48 52 56 58 62 63 66 70 71
  72 74 75 76 79 80 81 84 88 90 93 94 97 99 102 106 110 114 117 121 123 125
  126 130 132 135 140 143 144 148 150 153 157 161 164 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 124) :=
  covered_of_runs_from hV (top_valid 124) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part124
