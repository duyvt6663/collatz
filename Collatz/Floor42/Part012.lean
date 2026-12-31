import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 12 of 171 (112 runs). -/

namespace Collatz.Floor42.Part012

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  8, 136, 392, 328, 280, 152, 408, 56, 184, 440, 248, 504, 4, 260, 132, 388, 324, 196, 452, 100,
  356, 484, 12, 268, 140, 396, 76, 332, 460, 28, 284, 156, 412, 92, 348, 220, 476, 60, 316, 188,
  444, 380, 252, 508, 262, 134, 390, 198, 454, 102, 358, 486, 22, 86, 342, 214]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  0, 376, 347, 388, 364, 0, 0, 552, 541, 357, 369, 0, 354, 378, 0, 0, 529, 539, 344, 0, 352, 0,
  544, 535, 763, 735, 0, 0, 531, 540, 0, 362, 347, 543, 0, 547, 354, 354, 0, 0, 540, 564, 536, 0,
  555, 757, 728, 0, 386, 0, 350, 562, 549, 0, 0, 363, 363, 350, 357, 0, 0, 560, 555, 361, 347, 0,
  740, 0, 780, 548, 536, 0, 0, 363, 364, 528, 0, 556, 362, 384, 0, 0, 542, 585, 353, 343, 0, 766,
  816, 0, 0, 918, 908, 555, 0, 551, 738, 752, 0, 0, 559, 572, 355, 0, 365, 776, 728, 0, 0, 553,
  528, 368, 0, 374, 555, 534, 0, 0, 541, 529, 742, 0, 742, 0, 351, 386, 564, 0, 537, 353, 357, 0,
  529, 552, 0, 0, 551, 561, 769, 0, 741, 525, 0, 557, 367, 359, 0, 355, 0, 374, 540, 534, 0, 384,
  0, 368, 358, 351, 0, 0, 537, 537, 360, 0, 381, 377, 401, 0]

theorem paths_eq : openPaths subDepth (top 12) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 12) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 8 10 16 18 22 24 25 28 31 33 36 40 42 45 46 50 52 56 61 63 66 68 69 73
  75 78 82 84 87 88 91 92 93 96 97 100 102 105 106 109 111 114 118 120 122
  125 128 130 133 137 138 140 141 144 149 151 155 160 162 166 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 12) :=
  covered_of_runs_from hV (top_valid 12) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part012
