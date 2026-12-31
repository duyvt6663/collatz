import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 154 of 171 (112 runs). -/

namespace Collatz.Floor42.Part154

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  261, 133, 389, 69, 21, 149, 405, 309, 181, 437, 245, 501, 19, 147, 403, 51, 307, 179, 435, 371,
  243, 499, 11, 267, 139, 395, 75, 331, 203, 459, 43, 299, 427, 107, 363, 235, 491, 59, 315, 187,
  443, 123, 379, 507, 327, 199, 455, 39, 295, 103, 231, 487, 55, 183, 439, 375]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  354, 359, 0, 0, 547, 543, 359, 0, 355, 365, 374, 0, 359, 356, 0, 358, 0, 368, 524, 539, 0, 553,
  525, 0, 0, 526, 532, 760, 0, 744, 560, 0, 563, 368, 365, 0, 0, 352, 355, 363, 376, 0, 0, 551,
  556, 359, 356, 0, 0, 547, 558, 544, 0, 535, 741, 760, 0, 381, 0, 353, 549, 539, 0, 0, 363, 372,
  554, 0, 537, 749, 730, 0, 0, 542, 556, 346, 0, 358, 749, 726, 0, 0, 925, 919, 531, 0, 540, 764,
  744, 0, 0, 362, 344, 558, 0, 538, 0, 360, 355, 361, 0, 351, 560, 541, 0, 0, 529, 542, 750, 0,
  740, 723, 0, 735, 528, 553, 0, 0, 341, 366, 548, 0, 542, 357, 347, 0, 0, 565, 547, 346, 375, 0,
  367, 358, 0, 0, 540, 536, 364, 0, 360, 552, 536, 0, 0, 347, 368, 0, 526, 555, 731, 737, 0, 0,
  534, 550, 0, 372, 358, 362, 347, 0, 0, 547, 545, 345, 351, 0]

theorem paths_eq : openPaths subDepth (top 154) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 154) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 6 10 15 18 21 25 27 29 30 33 38 43 45 49 51 54 55 59 61 65 68 69 70 73
  75 78 79 82 83 84 87 88 92 95 98 102 106 108 110 111 113 114 118 120 123
  127 129 133 137 140 142 146 149 150 151 154 157 160 164 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 154) :=
  covered_of_runs_from hV (top_valid 154) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part154
