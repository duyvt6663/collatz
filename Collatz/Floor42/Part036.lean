import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 36 of 171 (112 runs). -/

namespace Collatz.Floor42.Part036

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  140, 396, 76, 332, 460, 44, 300, 172, 28, 284, 412, 220, 2, 258, 130, 386, 66, 194, 450, 34, 290,
  162, 418, 98, 354, 226, 482, 18, 274, 146, 82, 338, 210, 466, 10, 138, 394, 74, 330, 202, 458,
  42, 298, 170, 14, 78, 334, 206, 94, 350, 478, 190, 446, 126, 382, 254]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 357, 354, 562, 0, 544, 720, 719, 0, 0, 562, 568, 555, 533, 0, 0, 545, 538, 356, 0, 346, 367,
  357, 0, 354, 354, 0, 0, 532, 581, 353, 358, 0, 364, 369, 0, 0, 576, 538, 345, 0, 383, 747, 731,
  0, 0, 539, 570, 367, 0, 395, 0, 365, 342, 533, 0, 534, 353, 362, 0, 0, 554, 563, 552, 0, 537,
  748, 726, 0, 0, 743, 739, 548, 0, 549, 751, 751, 0, 0, 903, 937, 533, 0, 548, 359, 366, 0, 0,
  367, 371, 541, 549, 0, 0, 348, 357, 729, 0, 771, 530, 550, 0, 350, 351, 0, 366, 0, 347, 561, 546,
  0, 0, 746, 733, 581, 0, 541, 351, 365, 0, 0, 532, 549, 544, 0, 546, 381, 349, 0, 0, 368, 352, 0,
  356, 356, 560, 0, 551, 363, 357, 0, 0, 359, 377, 353, 351, 0, 0, 551, 537, 351, 359, 0, 542, 540,
  0, 0, 363, 354, 541, 0, 551, 728, 739, 0, 0, 539, 552]

theorem paths_eq : openPaths subDepth (top 36) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 36) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 6 7 10 12 16 18 22 28 30 34 38 41 43 46 48 53 56 58 62 65 66 67 70 71
  72 75 76 79 80 81 84 89 91 95 98 99 102 107 109 112 113 114 117 121 123 126
  131 135 138 143 148 150 153 157 159 162 163 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 36) :=
  covered_of_runs_from hV (top_valid 36) paths_eq (by decide) (by decide)
    (fun i hi => a60 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part036
