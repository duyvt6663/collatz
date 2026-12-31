import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 16 of 171 (112 runs). -/

namespace Collatz.Floor42.Part016

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  16, 272, 144, 80, 336, 208, 464, 304, 176, 432, 8, 264, 136, 392, 72, 328, 200, 40, 296, 168,
  424, 104, 360, 232, 488, 280, 152, 408, 88, 344, 216, 472, 4, 260, 388, 68, 324, 100, 228, 484,
  148, 340, 212, 468, 34, 162, 418, 354, 18, 274, 82, 210, 466, 306, 178, 434]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  575, 0, 545, 374, 347, 0, 0, 360, 355, 572, 536, 0, 0, 370, 348, 727, 0, 759, 538, 549, 0, 354,
  0, 365, 561, 548, 0, 0, 369, 354, 580, 541, 0, 0, 746, 745, 531, 0, 535, 361, 359, 0, 0, 540,
  558, 372, 0, 350, 349, 358, 0, 725, 0, 730, 539, 556, 0, 0, 355, 364, 547, 0, 546, 907, 933, 0,
  0, 739, 742, 764, 0, 735, 546, 537, 0, 367, 0, 351, 532, 534, 0, 0, 353, 348, 556, 0, 537, 767,
  733, 0, 0, 536, 578, 375, 0, 358, 746, 0, 712, 539, 561, 0, 547, 0, 544, 368, 361, 0, 0, 542,
  535, 391, 0, 382, 0, 378, 343, 542, 0, 562, 396, 0, 361, 360, 0, 360, 549, 547, 0, 0, 353, 352,
  347, 0, 358, 0, 364, 354, 535, 0, 558, 0, 397, 349, 0, 575, 547, 351, 0, 358, 539, 0, 537, 0,
  748, 735, 542, 0, 555, 0, 365, 367, 571, 0, 546, 354, 357, 0]

theorem paths_eq : openPaths subDepth (top 16) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 16) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  3 8 10 14 17 18 21 24 28 30 34 35 36 39 43 45 49 53 54 58 60 63 64 67 68
  69 71 72 75 78 82 84 87 88 91 93 96 98 99 102 105 109 111 116 119 122 126
  130 134 138 142 145 147 150 154 155 156 160 162 165 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 16) :=
  covered_of_runs_from hV (top_valid 16) paths_eq (by decide) (by decide)
    (fun i hi => a61 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part016
