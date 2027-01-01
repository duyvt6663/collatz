import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 126 of 171 (112 runs). -/

namespace Collatz.Floor42.Part126

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  37, 293, 165, 485, 149, 405, 85, 341, 213, 53, 309, 437, 275, 147, 403, 83, 339, 211, 467, 51,
  307, 435, 11, 267, 139, 395, 331, 203, 459, 43, 299, 171, 427, 107, 363, 235, 491, 27, 283, 411,
  91, 347, 219, 475, 7, 135, 391, 199, 455, 103, 359, 231, 279, 87, 343, 471]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  531, 0, 535, 355, 384, 0, 0, 357, 356, 352, 376, 0, 534, 569, 0, 0, 368, 372, 530, 0, 538, 734,
  735, 0, 0, 536, 553, 371, 361, 0, 0, 553, 536, 351, 362, 0, 360, 347, 0, 0, 530, 546, 372, 0,
  368, 547, 541, 0, 0, 719, 752, 538, 0, 548, 356, 362, 0, 0, 383, 361, 530, 0, 534, 0, 358, 373,
  350, 389, 0, 0, 537, 550, 542, 0, 535, 787, 737, 0, 355, 0, 356, 555, 536, 0, 0, 348, 377, 547,
  0, 530, 367, 364, 0, 0, 712, 726, 552, 0, 542, 571, 541, 0, 0, 748, 728, 940, 0, 912, 756, 762,
  0, 0, 352, 383, 547, 0, 559, 0, 356, 374, 360, 0, 369, 565, 603, 0, 0, 527, 536, 768, 0, 751,
  533, 0, 548, 0, 759, 795, 550, 0, 553, 344, 0, 360, 539, 548, 0, 609, 0, 546, 361, 376, 0, 0,
  351, 359, 0, 352, 383, 0, 361, 361, 549, 0, 530, 0, 354, 346]

theorem paths_eq : openPaths subDepth (top 126) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 126) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 8 12 16 18 21 22 25 27 31 33 37 41 44 46 49 50 51 54 59 62 65 70 72 75
  76 80 82 86 89 91 95 96 99 103 104 105 107 108 109 113 116 119 123 124 128
  129 131 132 136 137 138 141 144 147 150 155 160 162 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 126) :=
  covered_of_runs_from hV (top_valid 126) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part126
