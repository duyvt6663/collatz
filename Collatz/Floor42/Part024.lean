import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 24 of 171 (112 runs). -/

namespace Collatz.Floor42.Part024

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  32, 288, 160, 480, 144, 400, 80, 336, 208, 48, 304, 432, 36, 292, 164, 420, 100, 228, 484, 20,
  148, 404, 84, 340, 212, 468, 52, 308, 180, 436, 116, 372, 244, 500, 28, 284, 156, 412, 92, 348,
  476, 124, 252, 508, 174, 366, 238, 494, 30, 286, 414, 94, 350, 126, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  544, 551, 0, 0, 375, 347, 353, 0, 355, 0, 354, 394, 0, 574, 560, 347, 0, 376, 550, 551, 0, 0,
  745, 753, 554, 0, 530, 0, 347, 351, 565, 0, 543, 0, 363, 360, 0, 540, 536, 375, 0, 352, 717, 725,
  0, 0, 544, 532, 353, 0, 356, 0, 348, 360, 534, 0, 526, 355, 360, 0, 379, 0, 349, 533, 540, 0, 0,
  743, 740, 554, 0, 530, 349, 365, 0, 0, 552, 559, 797, 0, 748, 545, 525, 0, 0, 753, 747, 922, 0,
  926, 574, 552, 0, 0, 745, 756, 552, 0, 545, 400, 391, 0, 743, 0, 757, 534, 542, 0, 0, 350, 348,
  543, 0, 558, 353, 362, 0, 0, 603, 529, 371, 349, 0, 361, 0, 384, 0, 359, 373, 552, 0, 547, 0,
  360, 343, 0, 357, 354, 544, 0, 555, 350, 391, 0, 0, 731, 749, 539, 0, 559, 0, 549, 531, 361, 0,
  364, 551, 529, 0, 0, 348, 346, 349, 348, 0, 0, 536, 531]

theorem paths_eq : openPaths subDepth (top 24) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 24) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 8 13 15 18 22 23 24 28 30 34 37 39 42 43 46 48 53 56 58 63 67 68 69 72
  76 78 80 81 85 86 87 89 90 94 95 96 99 102 104 105 109 111 114 118 120 125
  129 133 137 140 142 146 147 151 153 156 160 163 167 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 24) :=
  covered_of_runs_from hV (top_valid 24) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part024
