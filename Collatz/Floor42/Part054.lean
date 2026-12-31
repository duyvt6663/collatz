import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 54 of 171 (112 runs). -/

namespace Collatz.Floor42.Part054

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  72, 328, 456, 168, 424, 104, 360, 232, 56, 312, 184, 504, 298, 106, 362, 490, 26, 154, 410, 218,
  474, 122, 378, 250, 70, 326, 454, 294, 166, 422, 102, 358, 230, 486, 46, 302, 430, 110, 366, 238,
  494, 30, 286, 158, 414, 350, 222, 478, 62, 318, 190, 446, 126, 382, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 369, 352, 611, 0, 542, 0, 369, 353, 0, 540, 539, 356, 0, 361, 542, 548, 0, 0, 739, 748, 539,
  0, 534, 548, 554, 0, 0, 355, 369, 353, 0, 371, 0, 359, 354, 360, 0, 365, 365, 0, 368, 570, 541,
  0, 354, 0, 355, 552, 546, 0, 765, 0, 736, 565, 580, 0, 353, 376, 0, 0, 530, 534, 528, 540, 0, 0,
  358, 393, 359, 0, 360, 361, 0, 350, 556, 542, 0, 374, 0, 362, 0, 360, 357, 544, 0, 540, 348, 368,
  0, 0, 526, 551, 733, 0, 737, 550, 545, 0, 0, 348, 358, 359, 0, 348, 542, 546, 0, 366, 0, 358,
  376, 356, 0, 0, 553, 550, 537, 0, 547, 744, 737, 0, 0, 370, 364, 537, 0, 528, 541, 559, 0, 0,
  772, 718, 350, 353, 0, 0, 552, 556, 352, 0, 358, 544, 532, 0, 0, 348, 371, 739, 0, 741, 550, 534,
  0, 0, 530, 556, 744, 0, 743, 897, 915, 0, 0, 764, 781]

theorem paths_eq : openPaths subDepth (top 54) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 54) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 7 10 12 15 19 20 21 24 28 32 36 41 43 47 49 51 53 54 57 61 63 67 71 75
  78 83 86 88 92 93 95 96 100 104 106 110 115 117 120 121 125 128 130 133 134
  136 140 143 145 149 152 153 157 159 161 162 163 166 167 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 54) :=
  covered_of_runs_from hV (top_valid 54) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part054
