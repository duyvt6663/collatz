import Collatz.Floor42.Defs

/-! Packed sieve from `2 ^ 41` to `2 ^ 42`: generated kernel checks, node 101 of 171 (112 runs). -/

namespace Collatz.Floor42.Part101

open Collatz.ResidueSieve Collatz.PackedSieve Collatz.Floor42

/- With asynchronous elaboration the memory of the Lean process grows with the number of
theorems in the file: 4.6 GiB instead of 1.4 GiB for the largest file. -/
set_option Elab.async false

/-- The open nodes below this node. -/
def paths : List ℕ := [
  9, 265, 393, 201, 25, 281, 153, 57, 313, 441, 121, 377, 75, 331, 459, 171, 427, 107, 363, 235,
  59, 315, 187, 507, 23, 279, 151, 55, 311, 183, 439, 119, 375, 503, 15, 271, 143, 399, 79, 335,
  207, 463, 47, 175, 431, 111, 367, 239, 495, 63, 319, 191, 447, 127, 255, 511]

/-- The number of groups of each run: for every open node, 1 for each class of `q mod 3`; zero for a
class whose starts are `2 mod 3`. -/
def groups : List ℕ := [
  356, 348, 0, 0, 537, 544, 383, 349, 0, 363, 357, 0, 0, 535, 527, 354, 0, 384, 370, 385, 0, 747,
  751, 0, 0, 536, 543, 546, 531, 0, 0, 368, 372, 579, 0, 561, 383, 351, 0, 0, 549, 558, 347, 384,
  0, 550, 541, 0, 0, 350, 351, 549, 0, 576, 720, 768, 0, 0, 524, 539, 554, 0, 541, 372, 364, 0, 0,
  372, 371, 353, 360, 0, 585, 0, 536, 351, 358, 0, 0, 357, 361, 0, 747, 724, 541, 0, 565, 360, 346,
  0, 0, 549, 546, 394, 0, 362, 541, 535, 0, 383, 0, 360, 369, 364, 0, 0, 536, 548, 543, 0, 573,
  771, 733, 0, 0, 744, 745, 537, 0, 549, 727, 769, 0, 0, 919, 900, 361, 0, 383, 0, 360, 349, 532,
  0, 545, 740, 734, 0, 0, 546, 550, 365, 0, 346, 552, 548, 0, 563, 559, 0, 0, 369, 356, 718, 0,
  730, 533, 544, 0, 0, 375, 360, 355, 357, 0, 0, 556, 567]

theorem paths_eq : openPaths subDepth (top 101) = paths := by decide +kernel

theorem paths_len : paths.length = 56 := by decide +kernel

/-- Run number `i` of this node: `2 ^ laneExp` lanes of 86 members each. -/
abbrev run (i : ℕ) : Bool :=
  runOKFrom bound bound0 laneBits memberExp laneExp groupSteps 86 1 subDepth (top 101) paths groups i

/-- The first `m` runs pass. -/
abbrev A (m : ℕ) : Prop := ∀ i < m, run i = true

theorem a0 : A 0 := forall_lt_zero _
/- One kernel evaluation for each number: theorem `a(k+1) : A m` from `a k`. -/
packed_chunks A a 0 :
  4 6 10 14 17 21 22 25 27 31 33 36 40 42 45 49 51 54 55 58 60 63 68 72 75
  80 83 84 87 91 93 96 99 103 107 110 111 112 115 116 117 120 121 124 125 126
  131 134 135 136 139 141 144 147 151 153 155 156 160 163 167 168

theorem covered (hV : VerifiedBelow bound0) : SubtreeCovered bound (top 101) :=
  covered_of_runs_from hV (top_valid 101) paths_eq (by decide) (by decide)
    (fun i hi => a62 i (Nat.lt_of_lt_of_eq hi (by rw [paths_len])))

end Collatz.Floor42.Part101
