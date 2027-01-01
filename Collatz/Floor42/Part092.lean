import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 92 of 171 (112 runs). -/

namespace Collatz.Floor42.Part092

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  296, 104, 360, 488, 24, 152, 408, 216, 472, 120, 376, 248, 68, 324, 452, 292, 164, 420, 100, 356,
  228, 484, 44, 300, 428, 108, 364, 236, 492, 28, 284, 156, 412, 348, 220, 476, 60, 316, 188, 444,
  124, 380, 252, 508, 70, 326, 454, 166, 422, 102, 358, 230, 54, 310, 182, 502]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  365, 0, 374, 352, 0, 358, 550, 535, 0, 362, 0, 352, 548, 538, 0, 744, 0, 731, 553, 536, 0, 372,
  350, 0, 0, 549, 563, 548, 561, 0, 0, 353, 390, 359, 0, 353, 355, 0, 351, 553, 539, 0, 346, 0,
  364, 0, 353, 370, 562, 0, 565, 348, 358, 0, 0, 549, 552, 760, 0, 793, 570, 532, 0, 0, 347, 357,
  350, 0, 363, 531, 534, 0, 343, 0, 392, 359, 367, 0, 0, 565, 568, 532, 0, 564, 743, 749, 0, 0,
  350, 357, 551, 0, 557, 541, 552, 0, 0, 735, 772, 351, 355, 0, 0, 537, 528, 350, 0, 381, 580, 600,
  0, 0, 360, 350, 730, 0, 726, 531, 558, 0, 0, 543, 532, 730, 0, 744, 924, 911, 0, 0, 725, 745, 0,
  365, 364, 573, 0, 548, 0, 356, 370, 0, 541, 573, 351, 0, 372, 544, 547, 0, 0, 718, 751, 536, 0,
  530, 533, 535, 0, 0, 372, 353, 356, 0, 358, 0, 362, 365]

theorem paths_eq : openPaths subDepth (top 92) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 92) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  5 7 11 13 15 17 18 21 25 27 31 35 39 42 47 50 52 56 57 59 60 64 68 70 74
  79 81 84 85 89 92 94 97 98 100 104 107 109 113 116 117 121 123 125 126 127
  130 131 134 137 140 143 146 148 151 152 153 156 160 164 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 92) :=
  covered_of_runs_from hV (top_valid 92) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part092
