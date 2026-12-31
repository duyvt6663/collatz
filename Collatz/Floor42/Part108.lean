import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 108 of 171 (112 runs). -/

namespace Collatz.Floor42.Part108

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  4, 260, 388, 36, 292, 164, 100, 356, 436, 116, 244, 500, 2, 258, 386, 34, 290, 162, 418, 98, 354,
  226, 42, 298, 170, 426, 362, 234, 490, 282, 154, 410, 90, 346, 218, 474, 58, 314, 186, 442, 122,
  378, 250, 506, 38, 294, 422, 230, 150, 406, 86, 342, 470, 54, 310, 182]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 361, 363, 566, 0, 534, 0, 368, 361, 551, 543, 0, 0, 751, 744, 525, 0, 524, 0, 552, 557, 357,
  0, 358, 0, 358, 358, 348, 0, 361, 0, 367, 359, 536, 0, 565, 365, 0, 359, 552, 538, 0, 356, 0,
  368, 0, 538, 541, 729, 0, 732, 577, 533, 0, 0, 350, 375, 539, 0, 547, 384, 370, 0, 0, 372, 354,
  374, 365, 0, 0, 553, 556, 550, 0, 536, 750, 736, 0, 350, 0, 362, 575, 557, 0, 0, 367, 372, 349,
  353, 0, 0, 536, 538, 353, 0, 374, 533, 535, 0, 0, 746, 735, 553, 0, 556, 398, 367, 0, 0, 545,
  546, 761, 0, 734, 897, 892, 0, 0, 736, 737, 732, 0, 773, 521, 563, 0, 0, 359, 349, 539, 0, 545,
  378, 0, 374, 538, 551, 0, 350, 0, 381, 375, 0, 354, 349, 370, 0, 0, 556, 553, 768, 0, 727, 557,
  570, 0, 540, 0, 536, 534, 545, 0, 0, 363, 356, 368, 0, 364]

theorem paths_eq : openPaths subDepth (top 108) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 108) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 7 9 13 14 15 19 21 26 31 33 36 39 42 46 48 50 51 55 57 60 65 70 72 75
  76 80 82 86 91 93 96 100 101 102 105 109 111 113 114 115 118 119 120 122 123
  127 129 132 135 138 143 148 150 152 153 156 159 163 167 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 108) :=
  covered_of_runs_from hV (top_valid 108) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part108
