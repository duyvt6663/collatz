import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 127 of 171 (112 runs). -/

namespace Collatz.Floor42.Part127

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  77, 205, 461, 45, 301, 365, 237, 493, 317, 189, 445, 125, 3, 259, 131, 387, 67, 323, 195, 451,
  35, 291, 163, 419, 99, 355, 483, 51, 179, 435, 115, 371, 243, 499, 75, 203, 459, 43, 299, 427,
  107, 363, 235, 491, 431, 111, 239, 495, 31, 287, 159, 95, 351, 383, 255, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 365, 351, 370, 373, 0, 0, 531, 535, 359, 0, 360, 545, 535, 0, 0, 539, 528, 553, 0, 538, 747,
  749, 0, 0, 356, 377, 545, 0, 540, 350, 350, 0, 0, 367, 354, 755, 0, 739, 609, 532, 0, 0, 760,
  737, 938, 0, 909, 565, 539, 0, 0, 728, 729, 588, 0, 538, 353, 346, 0, 0, 737, 721, 529, 0, 546,
  353, 371, 0, 0, 562, 545, 360, 0, 377, 565, 553, 0, 366, 0, 369, 364, 0, 359, 0, 354, 366, 547,
  0, 532, 764, 729, 0, 0, 541, 563, 372, 0, 358, 544, 553, 0, 367, 0, 347, 0, 362, 362, 532, 0,
  558, 362, 363, 0, 0, 528, 547, 348, 349, 0, 0, 361, 363, 536, 0, 555, 573, 528, 0, 0, 743, 749,
  0, 355, 366, 346, 0, 348, 0, 358, 356, 561, 0, 558, 553, 558, 0, 0, 721, 738, 558, 0, 574, 0,
  538, 567, 366, 0, 347, 0, 350, 361, 534, 0, 556, 352, 376, 0]

theorem paths_eq : openPaths subDepth (top 127) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 127) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 8 11 13 17 20 21 22 26 29 31 36 38 39 43 44 45 47 48 52 53 54 57 61 62
  63 66 70 72 75 78 83 87 90 91 94 96 99 102 107 110 112 116 118 123 126 130
  131 134 139 141 144 148 149 150 154 156 161 164 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 127) :=
  covered_of_runs_from hV (top_valid 127) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part127
