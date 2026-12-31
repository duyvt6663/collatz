import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 41 of 171 (112 runs). -/

namespace Collatz.Floor42.Part041

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 264, 392, 72, 328, 104, 232, 488, 152, 344, 216, 472, 20, 276, 148, 84, 340, 212, 468, 308,
  180, 436, 12, 268, 140, 396, 76, 332, 204, 44, 300, 172, 428, 108, 364, 236, 492, 284, 156, 412,
  92, 348, 220, 476, 38, 166, 422, 358, 22, 278, 86, 214, 470, 310, 182, 438]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  724, 0, 741, 555, 539, 0, 554, 0, 570, 358, 351, 0, 0, 533, 540, 367, 0, 363, 0, 380, 350, 536,
  0, 521, 353, 0, 356, 368, 0, 350, 520, 558, 0, 0, 371, 363, 549, 0, 549, 350, 356, 0, 0, 357,
  364, 545, 541, 0, 0, 384, 379, 749, 0, 731, 539, 561, 0, 352, 0, 358, 550, 559, 0, 0, 368, 350,
  534, 540, 0, 0, 758, 745, 543, 0, 538, 364, 399, 0, 0, 543, 541, 351, 0, 361, 358, 363, 0, 749,
  0, 729, 533, 571, 0, 0, 394, 346, 542, 0, 533, 896, 1016, 0, 0, 728, 722, 721, 0, 761, 535, 545,
  0, 373, 0, 353, 561, 547, 0, 0, 357, 376, 557, 0, 531, 739, 740, 0, 0, 551, 555, 352, 0, 358,
  378, 0, 366, 0, 357, 357, 550, 0, 539, 0, 350, 347, 0, 558, 546, 349, 0, 351, 529, 0, 559, 0,
  746, 764, 548, 0, 546, 0, 362, 364, 533, 0, 553, 378, 375, 0]

theorem paths_eq : openPaths subDepth (top 41) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 41) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  2 3 6 9 13 15 20 23 26 30 34 36 39 44 46 50 53 54 57 60 64 66 70 71 72
  75 79 81 85 89 90 94 96 99 100 103 104 105 107 108 111 114 118 120 123 124
  127 129 134 138 142 145 147 150 154 155 156 160 162 165 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 41) :=
  covered_of_runs_from hV (top_valid 41) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part041
