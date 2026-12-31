import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 69 of 171 (112 runs). -/

namespace Collatz.Floor42.Part069

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  1, 257, 129, 385, 65, 321, 193, 449, 33, 289, 417, 97, 353, 225, 481, 49, 305, 177, 433, 113,
  369, 497, 9, 137, 393, 41, 297, 169, 425, 361, 233, 489, 45, 173, 429, 365, 29, 285, 93, 221,
  477, 317, 189, 445, 11, 139, 395, 299, 171, 427, 235, 491, 59, 123, 379, 251]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 540, 524, 744, 0, 727, 536, 555, 0, 0, 344, 358, 738, 0, 764, 936, 903, 0, 0, 532, 535, 740,
  0, 744, 354, 361, 0, 0, 548, 561, 349, 386, 0, 0, 376, 351, 540, 0, 551, 537, 554, 0, 0, 738,
  753, 0, 781, 741, 549, 0, 537, 353, 385, 0, 0, 557, 530, 351, 0, 364, 532, 566, 0, 354, 0, 359,
  367, 361, 0, 361, 0, 364, 568, 550, 0, 361, 0, 361, 542, 548, 0, 0, 530, 554, 759, 0, 727, 0,
  365, 356, 543, 0, 538, 354, 372, 0, 370, 357, 0, 378, 0, 376, 534, 558, 0, 366, 0, 355, 543, 0,
  552, 369, 364, 0, 542, 556, 0, 761, 0, 733, 542, 575, 0, 347, 0, 365, 560, 525, 0, 0, 367, 363,
  370, 0, 350, 0, 350, 346, 539, 0, 543, 554, 0, 550, 523, 567, 0, 0, 734, 738, 0, 539, 557, 358,
  0, 367, 348, 0, 357, 545, 538, 0, 0, 359, 358, 377, 0, 346]

theorem paths_eq : openPaths subDepth (top 69) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 69) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 5 6 10 12 14 15 16 19 21 23 25 29 31 36 39 43 44 46 47 48 51 55 57 60
  63 67 72 75 78 82 84 86 89 92 94 99 102 105 108 111 114 117 119 120 123 126
  130 134 138 141 144 148 149 151 153 158 160 164 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 69) :=
  covered_of_runs_from hV (top_valid 69) paths_eq (by decide) (by decide)
    (fun i hi => a60 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part069
