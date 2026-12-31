import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 120 of 171 (112 runs). -/

namespace Collatz.Floor42.Part120

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  73, 329, 201, 169, 425, 105, 361, 489, 57, 313, 441, 249, 43, 107, 363, 235, 283, 155, 411, 219,
  475, 123, 379, 507, 71, 327, 199, 39, 167, 423, 103, 359, 231, 487, 47, 303, 175, 111, 367, 239,
  495, 31, 287, 159, 415, 95, 223, 479, 63, 319, 191, 447, 127, 383, 255, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  545, 559, 0, 0, 365, 383, 356, 0, 356, 361, 372, 0, 0, 543, 561, 738, 0, 734, 567, 550, 0, 546,
  0, 553, 359, 0, 356, 558, 572, 0, 364, 0, 376, 361, 0, 369, 356, 385, 0, 0, 543, 536, 369, 0,
  364, 359, 352, 0, 543, 540, 0, 0, 543, 536, 716, 0, 763, 532, 0, 555, 358, 354, 0, 361, 0, 353,
  553, 564, 0, 369, 0, 360, 0, 530, 550, 358, 0, 351, 365, 356, 0, 356, 0, 358, 0, 352, 357, 534,
  0, 545, 728, 751, 0, 0, 545, 531, 356, 0, 353, 544, 543, 0, 0, 534, 563, 350, 0, 355, 343, 360,
  0, 546, 0, 546, 365, 367, 0, 0, 730, 752, 536, 0, 549, 542, 545, 0, 0, 357, 349, 759, 0, 760,
  574, 551, 0, 0, 356, 356, 353, 358, 0, 0, 557, 519, 354, 0, 366, 585, 524, 0, 0, 562, 548, 751,
  0, 770, 775, 741, 0, 0, 544, 538, 763, 0, 771, 917, 900, 0]

theorem paths_eq : openPaths subDepth (top 120) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 120) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 8 13 15 17 18 21 24 27 30 35 40 42 46 49 53 54 56 57 60 65 67 71 74 77
  81 86 89 90 91 94 96 99 103 105 109 113 115 119 120 123 127 129 131 132 136
  139 143 146 148 152 153 155 156 157 160 162 164 165 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 120) :=
  covered_of_runs_from hV (top_valid 120) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part120
