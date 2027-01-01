import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 96 of 171 (112 runs). -/

namespace Collatz.Floor42.Part096

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  257, 129, 385, 193, 449, 97, 353, 481, 17, 81, 337, 209, 3, 131, 387, 323, 275, 147, 403, 51,
  179, 435, 243, 499, 7, 263, 135, 391, 71, 327, 455, 23, 279, 151, 407, 87, 343, 215, 471, 55,
  311, 183, 439, 375, 247, 503, 95, 351, 479, 319, 191, 447, 127, 383, 255, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  574, 555, 0, 0, 544, 557, 803, 0, 731, 566, 0, 571, 366, 362, 0, 362, 0, 355, 541, 540, 0, 351,
  0, 372, 358, 361, 0, 0, 528, 539, 350, 0, 379, 355, 354, 0, 0, 360, 348, 372, 355, 0, 0, 544,
  549, 415, 342, 0, 391, 370, 0, 0, 535, 553, 370, 0, 363, 0, 532, 527, 724, 775, 0, 0, 552, 540,
  0, 362, 356, 550, 0, 531, 727, 0, 744, 530, 544, 0, 0, 347, 357, 533, 0, 550, 346, 363, 0, 0,
  533, 532, 348, 341, 0, 773, 753, 0, 0, 955, 900, 553, 0, 550, 766, 760, 0, 0, 528, 538, 353, 0,
  361, 723, 740, 0, 0, 563, 550, 350, 0, 351, 516, 558, 0, 0, 543, 528, 720, 0, 732, 0, 354, 351,
  554, 0, 523, 364, 358, 0, 357, 343, 0, 0, 523, 550, 352, 361, 0, 352, 0, 359, 552, 550, 0, 0,
  356, 348, 538, 0, 535, 742, 725, 0, 0, 544, 549, 351, 0, 362]

theorem paths_eq : openPaths subDepth (top 96) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 96) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 6 8 9 12 17 19 23 28 30 34 39 43 45 49 53 56 59 60 61 64 67 69 72 74
  75 79 81 84 88 90 93 94 97 98 99 102 103 106 108 111 112 115 117 120 124
  126 128 131 134 136 142 144 149 151 155 158 159 160 163 165 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 96) :=
  covered_of_runs_from hV (top_valid 96) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part096
