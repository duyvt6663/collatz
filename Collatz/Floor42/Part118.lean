import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 118 of 171 (112 runs). -/

namespace Collatz.Floor42.Part118

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  0, 256, 128, 384, 64, 320, 192, 352, 224, 480, 8, 264, 136, 392, 328, 200, 456, 24, 280, 152,
  408, 88, 344, 216, 472, 56, 312, 184, 440, 120, 376, 248, 4, 260, 388, 196, 20, 276, 148, 52,
  308, 436, 116, 372, 2, 258, 130, 66, 322, 354, 226, 482, 402, 82, 210, 466]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  540, 0, 567, 740, 730, 0, 0, 546, 556, 356, 0, 354, 556, 578, 0, 0, 363, 370, 354, 0, 368, 362,
  354, 0, 0, 546, 553, 351, 0, 354, 0, 357, 391, 547, 0, 538, 535, 535, 0, 0, 747, 733, 368, 387,
  0, 0, 542, 549, 346, 0, 351, 540, 0, 544, 751, 732, 0, 0, 891, 949, 732, 0, 726, 729, 727, 0, 0,
  535, 548, 364, 0, 363, 546, 546, 0, 0, 528, 551, 729, 0, 739, 544, 541, 0, 0, 355, 358, 554, 0,
  578, 362, 362, 0, 0, 370, 359, 357, 385, 0, 0, 538, 540, 370, 373, 0, 374, 362, 0, 0, 526, 543,
  365, 0, 355, 365, 368, 0, 736, 728, 0, 0, 536, 524, 532, 539, 0, 0, 373, 360, 537, 0, 550, 0,
  576, 563, 744, 0, 785, 551, 545, 0, 557, 0, 529, 357, 364, 0, 359, 0, 382, 533, 546, 0, 0, 359,
  356, 354, 0, 351, 353, 368, 0, 350, 0, 361, 540, 560, 0]

theorem paths_eq : openPaths subDepth (top 118) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 118) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 4 7 9 12 16 20 25 27 32 35 37 40 41 43 47 50 53 54 55 58 59 60 62 63
  64 67 69 72 76 78 80 81 85 87 90 95 100 102 106 110 113 117 118 121 123 127
  129 133 135 137 138 141 144 149 151 155 159 164 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 118) :=
  covered_of_runs_from hV (top_valid 118) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part118
