import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 63 of 171 (112 runs). -/

namespace Collatz.Floor42.Part063

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  268, 76, 332, 460, 92, 348, 220, 188, 444, 124, 380, 508, 2, 258, 130, 386, 66, 322, 194, 18,
  274, 146, 402, 82, 338, 210, 466, 50, 306, 178, 434, 114, 242, 498, 90, 346, 218, 58, 186, 442,
  122, 378, 250, 506, 14, 142, 398, 302, 174, 430, 238, 494, 62, 126, 382, 254]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  363, 359, 0, 359, 386, 0, 0, 548, 570, 379, 356, 0, 0, 537, 552, 346, 0, 367, 376, 344, 0, 0,
  359, 375, 568, 0, 519, 725, 766, 0, 0, 540, 527, 549, 540, 0, 0, 526, 551, 752, 0, 759, 531, 534,
  0, 0, 357, 353, 538, 0, 551, 361, 362, 0, 0, 369, 371, 932, 0, 923, 756, 722, 0, 0, 759, 748,
  523, 0, 550, 375, 376, 0, 0, 556, 537, 567, 0, 535, 749, 754, 0, 0, 549, 537, 356, 0, 365, 760,
  740, 0, 0, 548, 524, 349, 0, 341, 0, 369, 355, 557, 0, 537, 544, 0, 551, 362, 351, 0, 0, 359,
  346, 365, 349, 0, 349, 0, 358, 547, 541, 0, 0, 749, 727, 534, 0, 542, 356, 361, 0, 0, 540, 544,
  0, 383, 372, 355, 366, 0, 0, 542, 568, 0, 555, 537, 539, 0, 534, 777, 751, 0, 547, 549, 0, 0,
  357, 360, 0, 354, 353, 542, 0, 562, 375, 359, 0, 0, 362, 356]

theorem paths_eq : openPaths subDepth (top 63) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 63) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 8 10 14 17 22 24 27 28 31 33 37 39 41 42 46 48 51 56 57 59 60 61 64 65
  66 69 73 75 78 79 82 84 87 88 91 93 98 101 104 106 111 116 118 121 122 123
  126 130 133 136 140 143 146 147 148 150 154 158 161 163 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 63) :=
  covered_of_runs_from hV (top_valid 63) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part063
