import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 155 of 171 (112 runs). -/

namespace Collatz.Floor42.Part155

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  65, 193, 449, 33, 289, 353, 225, 481, 305, 177, 433, 113, 5, 261, 133, 389, 69, 325, 197, 453,
  37, 293, 165, 101, 357, 229, 485, 53, 309, 181, 437, 117, 373, 245, 269, 141, 397, 45, 301, 173,
  429, 109, 237, 493, 271, 143, 399, 47, 175, 431, 239, 495, 319, 127, 383, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 355, 353, 358, 360, 0, 0, 528, 553, 352, 0, 352, 562, 534, 0, 0, 556, 533, 533, 0, 548, 749,
  730, 0, 0, 363, 350, 558, 0, 536, 353, 356, 0, 0, 359, 345, 0, 750, 730, 539, 0, 532, 364, 361,
  0, 0, 537, 551, 907, 0, 917, 746, 764, 0, 0, 725, 761, 559, 0, 525, 544, 547, 0, 0, 357, 345,
  361, 0, 351, 0, 538, 529, 383, 0, 387, 747, 757, 0, 0, 538, 556, 0, 538, 532, 734, 0, 752, 536,
  525, 0, 0, 384, 368, 536, 0, 552, 350, 361, 0, 0, 357, 350, 0, 357, 355, 545, 0, 579, 373, 381,
  0, 535, 0, 551, 347, 388, 0, 0, 737, 750, 545, 0, 533, 368, 358, 0, 346, 0, 366, 540, 557, 0,
  366, 353, 0, 0, 550, 568, 351, 0, 365, 0, 544, 545, 766, 723, 0, 0, 541, 548, 0, 368, 350, 554,
  0, 551, 357, 366, 0, 354, 376, 0, 0, 541, 538, 379, 371, 0]

theorem paths_eq : openPaths subDepth (top 155) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 155) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 8 11 13 17 20 21 22 26 29 31 37 38 39 42 46 48 50 51 52 55 56 57 60 64
  68 71 74 76 79 82 84 86 87 91 93 96 101 105 108 111 114 118 119 120 123 128
  130 133 137 140 143 144 145 148 151 153 156 160 164 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 155) :=
  covered_of_runs_from hV (top_valid 155) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part155
