import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 150 of 171 (112 runs). -/

namespace Collatz.Floor42.Part150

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
  552, 0, 542, 401, 355, 0, 0, 359, 375, 344, 0, 369, 587, 538, 0, 0, 714, 728, 578, 0, 557, 0,
  548, 543, 0, 357, 352, 536, 0, 537, 0, 359, 364, 0, 372, 375, 360, 0, 356, 553, 554, 0, 0, 383,
  365, 380, 0, 357, 549, 0, 533, 552, 545, 0, 0, 742, 760, 0, 557, 537, 352, 0, 388, 0, 353, 382,
  577, 0, 573, 0, 351, 378, 552, 564, 0, 0, 349, 369, 350, 0, 364, 0, 363, 358, 403, 344, 0, 0,
  540, 548, 722, 0, 763, 539, 542, 0, 0, 362, 380, 547, 0, 536, 516, 552, 0, 0, 361, 368, 343, 0,
  370, 0, 545, 583, 364, 0, 349, 730, 724, 0, 0, 563, 547, 526, 0, 579, 350, 384, 0, 0, 787, 733,
  552, 0, 555, 361, 371, 0, 364, 0, 351, 535, 539, 0, 0, 357, 352, 561, 0, 547, 572, 538, 0, 0,
  737, 718, 741, 0, 741, 539, 541, 0, 0, 727, 814, 900, 0, 915]

theorem paths_eq : openPaths subDepth (top 150) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 150) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 8 12 16 17 18 22 25 27 31 35 39 43 47 50 52 55 56 58 60 65 68 71 73 77
  82 85 89 90 92 93 97 99 102 106 110 113 116 118 121 123 126 130 131 132 135
  140 142 146 149 151 154 155 156 158 159 163 164 165 167 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 150) :=
  covered_of_runs_from hV (top_valid 150) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part150
