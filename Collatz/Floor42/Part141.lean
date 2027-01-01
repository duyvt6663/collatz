import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 141 of 171 (112 runs). -/

namespace Collatz.Floor42.Part141

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  44, 300, 428, 236, 156, 412, 92, 348, 476, 60, 316, 188, 34, 290, 162, 98, 354, 226, 482, 18,
  274, 146, 402, 82, 210, 466, 50, 306, 178, 434, 114, 370, 242, 498, 26, 154, 410, 90, 346, 218,
  474, 58, 314, 186, 270, 142, 398, 206, 462, 110, 366, 494, 30, 94, 350, 222]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  356, 0, 367, 559, 546, 0, 368, 0, 348, 337, 0, 360, 364, 349, 0, 0, 531, 580, 730, 0, 744, 541,
  537, 0, 574, 0, 533, 575, 561, 0, 0, 367, 346, 352, 0, 353, 0, 558, 535, 374, 0, 382, 357, 372,
  0, 560, 0, 559, 354, 361, 0, 0, 734, 746, 530, 0, 541, 551, 553, 0, 0, 356, 354, 723, 0, 753,
  553, 533, 0, 0, 353, 350, 364, 359, 0, 0, 538, 532, 377, 0, 354, 548, 566, 0, 0, 570, 536, 747,
  0, 742, 732, 736, 0, 0, 572, 552, 736, 0, 718, 939, 925, 0, 397, 0, 373, 0, 350, 386, 536, 0,
  546, 745, 723, 0, 0, 554, 534, 358, 0, 354, 553, 525, 0, 0, 551, 531, 338, 0, 344, 354, 353, 0,
  565, 540, 0, 0, 542, 549, 729, 0, 738, 523, 0, 536, 390, 371, 0, 362, 0, 379, 540, 531, 0, 366,
  0, 366, 365, 360, 0, 0, 552, 543, 349, 0, 374, 363, 363, 0]

theorem paths_eq : openPaths subDepth (top 141) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 141) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 6 11 16 18 20 21 24 27 31 35 38 41 45 48 52 53 54 57 61 63 65 66 70 73
  77 80 82 86 87 89 90 91 94 96 98 99 100 102 107 110 111 112 115 117 120 124
  126 130 133 137 138 140 141 144 149 151 155 160 162 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 141) :=
  covered_of_runs_from hV (top_valid 141) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part141
