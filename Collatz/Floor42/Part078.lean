import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 78 of 171 (112 runs). -/

namespace Collatz.Floor42.Part078

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  77, 333, 205, 173, 429, 109, 365, 493, 61, 317, 445, 253, 3, 259, 131, 387, 67, 323, 195, 451,
  35, 291, 163, 419, 99, 227, 483, 51, 307, 179, 115, 371, 243, 499, 75, 331, 203, 43, 171, 427,
  107, 363, 235, 491, 47, 111, 367, 239, 287, 159, 415, 223, 479, 127, 383, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  545, 0, 568, 355, 359, 0, 0, 382, 351, 360, 0, 357, 562, 529, 0, 0, 740, 776, 554, 0, 548, 0,
  531, 547, 0, 351, 365, 525, 0, 543, 0, 352, 348, 0, 365, 349, 937, 894, 0, 0, 737, 733, 757, 0,
  731, 534, 552, 0, 0, 362, 392, 554, 0, 549, 527, 532, 0, 0, 747, 720, 562, 0, 521, 364, 355, 0,
  0, 739, 764, 570, 0, 539, 344, 351, 0, 362, 0, 358, 529, 537, 0, 532, 527, 0, 0, 353, 362, 383,
  0, 385, 0, 557, 562, 384, 0, 357, 754, 735, 0, 0, 545, 531, 562, 538, 0, 0, 356, 352, 371, 0,
  362, 0, 372, 349, 341, 367, 0, 0, 540, 590, 746, 0, 754, 526, 523, 0, 0, 364, 371, 553, 0, 536,
  361, 0, 377, 538, 547, 0, 0, 370, 348, 365, 0, 360, 538, 0, 547, 554, 569, 0, 0, 726, 735, 0,
  541, 546, 343, 0, 369, 0, 368, 357, 557, 0, 544, 0, 368, 360]

theorem paths_eq : openPaths subDepth (top 78) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 78) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 8 12 16 17 18 22 25 27 31 35 36 37 40 41 42 44 45 49 51 54 58 59 60 63
  67 68 69 72 77 79 82 86 91 93 96 97 100 102 106 110 114 118 120 122 123 127
  129 132 135 139 143 146 148 151 152 154 156 161 164 167 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 78) :=
  covered_of_runs_from hV (top_valid 78) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part078
