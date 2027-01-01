import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 67 of 171 (112 runs). -/

namespace Collatz.Floor42.Part067

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 264, 328, 200, 456, 40, 168, 424, 280, 152, 408, 88, 394, 74, 202, 458, 346, 218, 474, 58,
  314, 122, 250, 506, 6, 262, 390, 70, 326, 198, 454, 38, 166, 422, 14, 142, 398, 78, 334, 206,
  462, 30, 286, 158, 414, 94, 350, 222, 478, 62, 318, 446, 126, 382, 254, 510]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  380, 356, 0, 0, 548, 547, 539, 0, 534, 562, 552, 0, 0, 720, 735, 360, 0, 353, 0, 352, 383, 530,
  0, 548, 361, 0, 353, 550, 531, 0, 0, 370, 347, 360, 0, 378, 350, 0, 344, 357, 354, 0, 364, 0,
  361, 548, 545, 0, 364, 0, 345, 542, 549, 0, 0, 354, 342, 529, 0, 539, 404, 364, 0, 555, 561, 0,
  740, 0, 799, 527, 532, 0, 0, 370, 384, 539, 0, 537, 0, 360, 362, 362, 0, 361, 529, 565, 0, 0,
  565, 552, 755, 0, 772, 351, 364, 0, 347, 0, 357, 525, 537, 0, 367, 366, 0, 342, 0, 349, 534, 553,
  0, 0, 758, 757, 552, 0, 537, 399, 360, 0, 0, 557, 544, 0, 541, 545, 718, 0, 731, 552, 540, 0, 0,
  345, 353, 746, 0, 732, 887, 950, 0, 0, 542, 558, 738, 0, 761, 388, 356, 0, 0, 544, 551, 370, 363,
  0, 0, 358, 355, 538, 0, 535, 554, 557, 0, 0, 758, 737]

theorem paths_eq : openPaths subDepth (top 67) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 67) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 6 9 13 14 17 21 24 27 31 35 39 44 46 50 52 56 59 61 64 66 68 69 73 75
  79 83 85 89 90 92 94 99 102 107 109 112 113 114 117 121 124 126 128 129 133
  135 137 138 139 142 144 146 148 152 154 159 162 166 167 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 67) :=
  covered_of_runs_from hV (top_valid 67) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part067
