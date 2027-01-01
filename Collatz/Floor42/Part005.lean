import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 5 of 171 (112 runs). -/

namespace Collatz.Floor42.Part005

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  257, 65, 321, 449, 81, 337, 209, 177, 433, 113, 369, 497, 3, 131, 387, 291, 163, 419, 227, 483,
  51, 115, 371, 243, 7, 263, 135, 391, 71, 327, 199, 455, 39, 295, 167, 423, 103, 231, 487, 55,
  311, 183, 119, 375, 247, 503, 79, 335, 207, 47, 175, 431, 111, 367, 239, 495]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 356, 346, 0, 361, 363, 534, 0, 543, 0, 352, 355, 519, 0, 539, 388, 366, 0, 0, 370, 360, 362,
  0, 403, 529, 555, 0, 0, 755, 756, 548, 0, 581, 0, 548, 552, 353, 0, 365, 0, 372, 355, 536, 0,
  544, 534, 0, 537, 545, 528, 0, 0, 752, 785, 0, 544, 558, 351, 0, 349, 357, 0, 396, 549, 539, 0,
  0, 368, 392, 348, 0, 361, 910, 887, 0, 0, 741, 769, 761, 0, 758, 529, 539, 0, 0, 364, 362, 540,
  0, 529, 537, 555, 0, 0, 751, 754, 546, 0, 553, 372, 347, 0, 0, 753, 733, 565, 0, 568, 365, 344,
  0, 354, 0, 367, 549, 519, 0, 539, 537, 0, 0, 357, 370, 363, 0, 363, 0, 549, 532, 349, 0, 386,
  751, 737, 0, 0, 539, 542, 586, 526, 0, 0, 355, 361, 353, 0, 371, 0, 347, 376, 345, 358, 0, 0,
  578, 568, 725, 0, 735, 556, 540, 0, 0, 356, 351, 553, 0, 533]

theorem paths_eq : openPaths subDepth (top 5) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 5) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 8 11 14 16 21 24 28 29 30 34 36 41 44 47 49 52 53 55 57 62 64 68 72 73
  76 77 78 80 81 85 87 90 94 95 96 99 103 104 105 108 113 115 118 122 127 129
  132 133 136 138 142 146 150 154 156 158 159 163 165 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 5) :=
  covered_of_runs_from hV (top_valid 5) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part005
